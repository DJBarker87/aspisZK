import AspisPinnedSemanticMessage13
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
theorem frame13Model_bytes : rowBytes pinnedParsed 13 = sem13MessageBytes := by
  change (pinnedParsed.semantic[13]?.getD []) = _
  rw [pinned_semantic_rows]
  exact sem13Logical_bytes
theorem frame13Bound : sem13MessageBytes.length ≤ SelectedTranscriptParams.D := by
  change sem13MessageBytes.length ≤ 3717
  simp only [sem13MessageBytes, List.length_append, octets_length, List.length_cons, List.length_nil] <;> omega
def row13Carrier : SelectedTranscriptParams.Message := ⟨sem13MessageBytes,frame13Bound⟩
theorem row13Erased : LiteralTranscript.erase (pinnedInput.proof 13) = .payload row13Carrier := by
  change LiteralTranscript.erase (Messages.baseMsgs proofBytes pinnedParsed 13) = _
  rw [Messages.baseMsgs, ite_eq_right (by omega : (13:Nat) ≠ 0), ite_eq_left (by omega : (13:Nat)<33)]
  have view : Messages.storedView proofBytes pinnedParsed = pinnedParsed := rfl
  rw [view, frame13Model_bytes]
  have bounded : Messages.bounded sem13MessageBytes = row13Carrier := Subtype.ext (Messages.bounded_exact _ frame13Bound)
  rw [bounded]
  rfl
def frame13ConcreteAtom000 : Bytes := octets [245,118,59,17,39,101,73,110,67,96,181,224,153,246,148,163,243,76,247,138,217,176,89,118,69,181,11,230,157,154,228,228]
theorem frame13ConcreteAtom000_length : frame13ConcreteAtom000.length = 32 := by rfl
def frame13ConcreteAtom001 : Bytes := octets [0,173]
theorem frame13ConcreteAtom001_length : frame13ConcreteAtom001.length = 2 := by rfl
def frame13ConcreteAtom002 : Bytes := octets [0,0,0,0,0]
theorem frame13ConcreteAtom002_length : frame13ConcreteAtom002.length = 5 := by rfl
def frame13ConcreteAtom003 : Bytes := octets [245,118,59,17,39,101,73,110,67,96,181,224,153,246,148,163,243,76,247,138,217,176,89,118,69,181,11,230,157,154,228,228,0,173,0,0,0,0,0]
theorem frame13ConcreteAtom003_length : frame13ConcreteAtom003.length = 39 := by rfl
def frame13Concrete : Bytes := frame13ConcreteAtom000 ++ frame13ConcreteAtom001 ++ frame13ConcreteAtom002
def frame13ConcreteRight : Bytes := frame13ConcreteAtom003
theorem frame13ConcreteRight_source : request0040 = frame13ConcreteRight := by rfl
attribute [local irreducible] frame13ConcreteAtom000 frame13ConcreteAtom001 frame13ConcreteAtom002 frame13ConcreteAtom003
theorem frame13ConcreteCell000 : slice frame13Concrete 0 64 = slice frame13ConcreteRight 0 64 := by
  simp only [slice, frame13Concrete, frame13ConcreteRight, frame13ConcreteAtom000, frame13ConcreteAtom001, frame13ConcreteAtom002, frame13ConcreteAtom003, frame13ConcreteAtom000_length, frame13ConcreteAtom001_length, frame13ConcreteAtom002_length, frame13ConcreteAtom003_length, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
theorem frame13Concrete_eq : frame13Concrete = request0040 := by
  rw [frame13ConcreteRight_source]
  apply eq_from_slices 1 64 _ _ (by simp only [frame13Concrete, frame13ConcreteAtom000_length, frame13ConcreteAtom001_length, frame13ConcreteAtom002_length, frame13ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega) (by simp only [frame13ConcreteRight, frame13ConcreteAtom000_length, frame13ConcreteAtom001_length, frame13ConcreteAtom002_length, frame13ConcreteAtom003_length, List.length_append, List.length_cons, List.length_nil] <;> omega)
  intro i hi
  interval_cases i
  · exact frame13ConcreteCell000
attribute [local irreducible] sem13MessageBytes
theorem frame13Address : RawTranscriptFrameBytes.absorb reply0039 13 row13Carrier.val = request0040 := by
  have stateBytes : bytes reply0039 = octets [245,118,59,17,39,101,73,110,67,96,181,224,153,246,148,163,243,76,247,138,217,176,89,118,69,181,11,230,157,154,228,228] := byteState_bytes _ (by rfl)
  rw [RawTranscriptFrameBytes.absorb, stateBytes]
  unfold row13Carrier sem13MessageBytes RawTranscriptFrameBytes.label
  with_unfolding_all exact frame13Concrete_eq
#print axioms row13Erased
#print axioms frame13Address
end AspisRefine.Pinned
