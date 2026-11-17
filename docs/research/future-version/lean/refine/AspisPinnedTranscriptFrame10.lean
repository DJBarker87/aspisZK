import AspisPinnedSemanticMessage10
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
theorem frame10Model_bytes : rowBytes pinnedParsed 10 = sem10MessageBytes := by
  change (pinnedParsed.semantic[10]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem10Logical_bytes
theorem frame10Bound : sem10MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem10MessageBytes.length ≤ 3717
  simp only [sem10MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row10Carrier : SelectedTranscriptParams.Message := ⟨sem10MessageBytes,frame10Bound⟩
theorem row10Erased : LiteralTranscript.erase (pinnedInput.proof 10) = .payload row10Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 10) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (10:Nat) ≠ 0), ite_eq_left (by omega : (10:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame10Model_bytes]
  have bounded : Messages.bounded sem10MessageBytes = row10Carrier := Subtype.ext (Messages.bounded_exact _ frame10Bound)
  rw [bounded]
  rfl
def frame10ConcreteAtom000 : Bytes := octets [235,101,199,18,130,1,2,72,178,14,114,90,198,166,182,168,251,98,89,170,50,194,175,3,61,70,68,241,22,143,93,219]
theorem frame10ConcreteAtom000_length : frame10ConcreteAtom000.length = 32 := by rfl
def frame10ConcreteAtom001 : Bytes := octets [0,170]
theorem frame10ConcreteAtom001_length : frame10ConcreteAtom001.length = 2 := by rfl
def frame10ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame10ConcreteAtom002_length : frame10ConcreteAtom002.length = 5 := by rfl
def frame10ConcreteAtom003 : Bytes := octets [235,101,199,18,130,1,2,72,178,14,114,90,198,166,182,168,251,98,89,170,50,194,175,3,61,70,68,241,22,143,93,219,0,170,0,0,0,0,0]
theorem frame10ConcreteAtom003_length : frame10ConcreteAtom003.length = 39 := by rfl
def frame10Concrete : Bytes := frame10ConcreteAtom000 ++ frame10ConcreteAtom001 ++ frame10ConcreteAtom002
def frame10ConcreteRight : Bytes := frame10ConcreteAtom003
theorem frame10ConcreteRight_source : request0031 = frame10ConcreteRight := by rfl
attribute [local irreducible] frame10ConcreteAtom000 frame10ConcreteAtom001 frame10ConcreteAtom002 frame10ConcreteAtom003
theorem frame10ConcreteCell000 : slice frame10Concrete 0 64 = slice frame10ConcreteRight 0 64 := by
  simp only [slice, frame10Concrete, frame10ConcreteRight, frame10ConcreteAtom000, frame10ConcreteAtom001, frame10ConcreteAtom002, frame10ConcreteAtom003, frame10ConcreteAtom000_length, frame10ConcreteAtom001_length, frame10ConcreteAtom002_length, frame10ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame10Concrete_eq : frame10Concrete = request0031 := by
  rw [frame10ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame10Concrete, frame10ConcreteAtom000_length, frame10ConcreteAtom001_length, frame10ConcreteAtom002_length, frame10ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame10ConcreteRight, frame10ConcreteAtom000_length, frame10ConcreteAtom001_length, frame10ConcreteAtom002_length, frame10ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame10ConcreteCell000
attribute [local irreducible] sem10MessageBytes
theorem frame10Address : RawTranscriptFrameBytes.absorb reply0030 10 row10Carrier.val = request0031 := by
  have stateBytes : bytes reply0030 = octets [235,101,199,18,130,1,2,72,178,14,114,90,198,166,182,168,251,98,89,170,50,194,175,3,61,70,68,241,22,143,93,219] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row10Carrier sem10MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame10Concrete_eq
#print axioms row10Erased
#print axioms frame10Address
end AspisRefine.Pinned
