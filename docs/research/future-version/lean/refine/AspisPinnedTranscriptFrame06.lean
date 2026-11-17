import AspisPinnedSemanticMessage06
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
theorem frame06Model_bytes : rowBytes pinnedParsed 6 = sem06MessageBytes := by
  change (pinnedParsed.semantic[6]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem06Logical_bytes
theorem frame06Bound : sem06MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem06MessageBytes.length ≤ 3717
  simp only [sem06MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row06Carrier : SelectedTranscriptParams.Message := ⟨sem06MessageBytes,frame06Bound⟩
theorem row06Erased : LiteralTranscript.erase (pinnedInput.proof 6) = .payload row06Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 6) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (6:Nat) ≠ 0), ite_eq_left (by omega : (6:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame06Model_bytes]
  have bounded : Messages.bounded sem06MessageBytes = row06Carrier := Subtype.ext (Messages.bounded_exact _ frame06Bound)
  rw [bounded]
  rfl
def frame06ConcreteAtom000 : Bytes := octets [120,223,102,140,168,66,121,74,131,69,194,48,165,204,106,231,98,119,21,229,83,12,197,101,21,31,116,14,80,65,247,96]
theorem frame06ConcreteAtom000_length : frame06ConcreteAtom000.length = 32 := by rfl
def frame06ConcreteAtom001 : Bytes := octets [0,166]
theorem frame06ConcreteAtom001_length : frame06ConcreteAtom001.length = 2 := by rfl
def frame06ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame06ConcreteAtom002_length : frame06ConcreteAtom002.length = 5 := by rfl
def frame06ConcreteAtom003 : Bytes := octets [120,223,102,140,168,66,121,74,131,69,194,48,165,204,106,231,98,119,21,229,83,12,197,101,21,31,116,14,80,65,247,96,0,166,0,0,0,0,0]
theorem frame06ConcreteAtom003_length : frame06ConcreteAtom003.length = 39 := by rfl
def frame06Concrete : Bytes := frame06ConcreteAtom000 ++ frame06ConcreteAtom001 ++ frame06ConcreteAtom002
def frame06ConcreteRight : Bytes := frame06ConcreteAtom003
theorem frame06ConcreteRight_source : request0019 = frame06ConcreteRight := by rfl
attribute [local irreducible] frame06ConcreteAtom000 frame06ConcreteAtom001 frame06ConcreteAtom002 frame06ConcreteAtom003
theorem frame06ConcreteCell000 : slice frame06Concrete 0 64 = slice frame06ConcreteRight 0 64 := by
  simp only [slice, frame06Concrete, frame06ConcreteRight, frame06ConcreteAtom000, frame06ConcreteAtom001, frame06ConcreteAtom002, frame06ConcreteAtom003, frame06ConcreteAtom000_length, frame06ConcreteAtom001_length, frame06ConcreteAtom002_length, frame06ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame06Concrete_eq : frame06Concrete = request0019 := by
  rw [frame06ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame06Concrete, frame06ConcreteAtom000_length, frame06ConcreteAtom001_length, frame06ConcreteAtom002_length, frame06ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame06ConcreteRight, frame06ConcreteAtom000_length, frame06ConcreteAtom001_length, frame06ConcreteAtom002_length, frame06ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame06ConcreteCell000
attribute [local irreducible] sem06MessageBytes
theorem frame06Address : RawTranscriptFrameBytes.absorb reply0018 6 row06Carrier.val = request0019 := by
  have stateBytes : bytes reply0018 = octets [120,223,102,140,168,66,121,74,131,69,194,48,165,204,106,231,98,119,21,229,83,12,197,101,21,31,116,14,80,65,247,96] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row06Carrier sem06MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame06Concrete_eq
#print axioms row06Erased
#print axioms frame06Address
end AspisRefine.Pinned
